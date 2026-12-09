use std::cmp::Ordering;
use std::fmt;

/// Arbitrary-precision non-negative integer stored in little-endian base-2^64 limbs.
/// Invariant: no trailing zero limbs (`limbs.last() != Some(&0)`).
#[derive(Clone, PartialEq, Eq, Default)]
pub struct BigUint {
    limbs: Vec<u64>,
}

const KARATSUBA_THRESHOLD: usize = 32;

impl BigUint {
    #[inline]
    pub const fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0]),
            _ => None,
        }
    }

    #[inline]
    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub fn add_u64(&mut self, mut carry: u64) {
        if carry == 0 {
            return;
        }
        for limb in &mut self.limbs {
            let (sum, ov) = limb.overflowing_add(carry);
            *limb = sum;
            if !ov {
                return;
            }
            carry = 1;
        }
        self.limbs.push(carry);
    }

    pub fn sub_u64(&mut self, mut borrow: u64) {
        if borrow == 0 {
            return;
        }
        for limb in &mut self.limbs {
            let (diff, ov) = limb.overflowing_sub(borrow);
            *limb = diff;
            if !ov {
                self.trim();
                return;
            }
            borrow = 1;
        }
        panic!("BigUint underflow in sub_u64");
    }

    pub fn add_assign(&mut self, rhs: &BigUint) {
        if rhs.is_zero() {
            return;
        }
        if self.limbs.len() < rhs.limbs.len() {
            self.limbs.resize(rhs.limbs.len(), 0);
        }
        let mut carry = 0u128;
        for i in 0..rhs.limbs.len() {
            let sum = (self.limbs[i] as u128) + (rhs.limbs[i] as u128) + carry;
            self.limbs[i] = sum as u64;
            carry = sum >> 64;
        }
        let mut i = rhs.limbs.len();
        while carry != 0 {
            if i < self.limbs.len() {
                let sum = (self.limbs[i] as u128) + carry;
                self.limbs[i] = sum as u64;
                carry = sum >> 64;
                i += 1;
            } else {
                self.limbs.push(carry as u64);
                carry = 0;
            }
        }
    }

    pub fn add(&self, rhs: &BigUint) -> BigUint {
        let mut out = self.clone();
        out.add_assign(rhs);
        out
    }

    pub fn sub_assign(&mut self, rhs: &BigUint) {
        if rhs.is_zero() {
            return;
        }
        assert!(self.limbs.len() >= rhs.limbs.len(), "BigUint underflow");
        let mut borrow = 0u64;
        for i in 0..rhs.limbs.len() {
            let (d1, b1) = self.limbs[i].overflowing_sub(rhs.limbs[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            self.limbs[i] = d2;
            borrow = (b1 as u64) + (b2 as u64);
        }
        let mut i = rhs.limbs.len();
        while borrow != 0 {
            assert!(i < self.limbs.len(), "BigUint underflow");
            let (d, b) = self.limbs[i].overflowing_sub(borrow);
            self.limbs[i] = d;
            borrow = b as u64;
            i += 1;
        }
        self.trim();
    }

    pub fn sub(&self, rhs: &BigUint) -> BigUint {
        let mut out = self.clone();
        out.sub_assign(rhs);
        out
    }

    pub fn mul_u64(&self, rhs: u64) -> BigUint {
        if self.is_zero() || rhs == 0 {
            return BigUint::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u128;
        let r = rhs as u128;
        for &limb in &self.limbs {
            let prod = (limb as u128) * r + carry;
            out.push(prod as u64);
            carry = prod >> 64;
        }
        if carry != 0 {
            out.push(carry as u64);
        }
        BigUint { limbs: out }
    }

    pub fn mul(&self, rhs: &BigUint) -> BigUint {
        if self.is_zero() || rhs.is_zero() {
            return BigUint::zero();
        }
        if self.limbs.len() == 1 {
            return rhs.mul_u64(self.limbs[0]);
        }
        if rhs.limbs.len() == 1 {
            return self.mul_u64(rhs.limbs[0]);
        }
        let mut out = mul_slices(&self.limbs, &rhs.limbs);
        while out.last() == Some(&0) {
            out.pop();
        }
        BigUint { limbs: out }
    }

    pub fn div_rem_u64(&self, rhs: u64) -> (BigUint, u64) {
        assert!(rhs != 0, "division by zero");
        if self.is_zero() {
            return (BigUint::zero(), 0);
        }
        let mut q = vec![0u64; self.limbs.len()];
        let mut rem = 0u128;
        let d = rhs as u128;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 64) | (self.limbs[i] as u128);
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        let mut out = BigUint { limbs: q };
        out.trim();
        (out, rem as u64)
    }

    pub fn div_rem(&self, rhs: &BigUint) -> (BigUint, BigUint) {
        assert!(!rhs.is_zero(), "division by zero");
        match self.cmp(rhs) {
            Ordering::Less => return (BigUint::zero(), self.clone()),
            Ordering::Equal => return (BigUint::from_u64(1), BigUint::zero()),
            Ordering::Greater => {}
        }
        if rhs.limbs.len() == 1 {
            let (q, r) = self.div_rem_u64(rhs.limbs[0]);
            return (q, BigUint::from_u64(r));
        }

        let u32_u = to_u32_digits(&self.limbs);
        let u32_v = to_u32_digits(&rhs.limbs);
        let (q32, r32) = knuth_div_u32(&u32_u, &u32_v);
        (from_u32_digits(&q32), from_u32_digits(&r32))
    }

    fn shl_8(&mut self) {
        if self.is_zero() {
            return;
        }
        let mut carry = 0u64;
        for limb in &mut self.limbs {
            let next_carry = *limb >> 56;
            *limb = (*limb << 8) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    fn shr_8(&mut self) -> u8 {
        if self.is_zero() {
            return 0;
        }
        let low = (self.limbs[0] & 0xFF) as u8;
        let mut carry = 0u64;
        for limb in self.limbs.iter_mut().rev() {
            let next_carry = *limb << 56;
            *limb = (*limb >> 8) | carry;
            carry = next_carry;
        }
        self.trim();
        low
    }

    /// Exact bijection from `BigUint` (N >= 0) to big-endian bijective base-256 bytes:
    ///   0 <-> []
    ///   1..=256 <-> [0x00]..=[0xFF]
    ///   257..=65792 <-> [0x00, 0x00]..=[0xFF, 0xFF]
    pub fn to_bijective_bytes(&self) -> Vec<u8> {
        let mut n = self.clone();
        let mut out = Vec::with_capacity(n.limbs.len() * 8 + 1);
        while !n.is_zero() {
            n.sub_u64(1);
            out.push(n.shr_8());
        }
        out.reverse();
        out
    }

    /// Exact inverse of `to_bijective_bytes`. Every byte slice maps to a unique `BigUint`.
    pub fn from_bijective_bytes(bytes: &[u8]) -> BigUint {
        let mut n = BigUint::zero();
        for &b in bytes {
            n.shl_8();
            n.add_u64(b as u64 + 1);
        }
        n
    }

    pub fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut n = self.clone();
        let mut chunks = Vec::new();
        while !n.is_zero() {
            let (q, r) = n.div_rem_u64(1_000_000_000_000_000_000);
            chunks.push(r);
            n = q;
        }
        let mut s = format!("{}", chunks.pop().unwrap());
        for c in chunks.into_iter().rev() {
            s.push_str(&format!("{:018}", c));
        }
        s
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for (&a, &b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    match a.cmp(&b) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Debug for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec_string())
    }
}

impl fmt::Display for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec_string())
    }
}

fn trim_slice(mut s: &[u64]) -> &[u64] {
    while let Some(&0) = s.last() {
        s = &s[..s.len() - 1];
    }
    s
}

fn mul_schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &ai) in a.iter().enumerate() {
        let mut carry = 0u128;
        let ai128 = ai as u128;
        for (j, &bj) in b.iter().enumerate() {
            let acc = (out[i + j] as u128) + ai128 * (bj as u128) + carry;
            out[i + j] = acc as u64;
            carry = acc >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    out
}

fn add_slices(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = 0u128;
    for i in 0..n {
        let ai = a.get(i).copied().unwrap_or(0) as u128;
        let bi = b.get(i).copied().unwrap_or(0) as u128;
        let sum = ai + bi + carry;
        out.push(sum as u64);
        carry = sum >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    out
}

fn sub_slices_in_place(a: &mut Vec<u64>, b: &[u64]) {
    let mut borrow = 0u64;
    for i in 0..b.len() {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        a[i] = d2;
        borrow = (b1 as u64) + (b2 as u64);
    }
    let mut i = b.len();
    while borrow != 0 {
        let (d, b1) = a[i].overflowing_sub(borrow);
        a[i] = d;
        borrow = b1 as u64;
        i += 1;
    }
}

fn add_shifted_in_place(dst: &mut [u64], src: &[u64], shift: usize) {
    let mut carry = 0u128;
    for (i, &s) in src.iter().enumerate() {
        let idx = i + shift;
        let sum = (dst[idx] as u128) + (s as u128) + carry;
        dst[idx] = sum as u64;
        carry = sum >> 64;
    }
    let mut idx = src.len() + shift;
    while carry != 0 {
        let sum = (dst[idx] as u128) + carry;
        dst[idx] = sum as u64;
        carry = sum >> 64;
        idx += 1;
    }
}

fn mul_slices(a: &[u64], b: &[u64]) -> Vec<u64> {
    let a = trim_slice(a);
    let b = trim_slice(b);
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    if a.len() < KARATSUBA_THRESHOLD || b.len() < KARATSUBA_THRESHOLD {
        return mul_schoolbook(a, b);
    }
    let m = a.len().max(b.len()).div_ceil(2);
    let (a0, a1) = if a.len() > m { (&a[..m], &a[m..]) } else { (a, &[][..]) };
    let (b0, b1) = if b.len() > m { (&b[..m], &b[m..]) } else { (b, &[][..]) };

    let z0 = mul_slices(a0, b0);
    let z2 = mul_slices(a1, b1);
    let a01 = add_slices(a0, a1);
    let b01 = add_slices(b0, b1);
    let mut z1 = mul_slices(&a01, &b01);
    sub_slices_in_place(&mut z1, &z0);
    sub_slices_in_place(&mut z1, &z2);
    while z1.last() == Some(&0) {
        z1.pop();
    }

    let mut out = vec![0u64; a.len() + b.len()];
    add_shifted_in_place(&mut out, &z0, 0);
    add_shifted_in_place(&mut out, &z1, m);
    add_shifted_in_place(&mut out, &z2, 2 * m);
    out
}

fn to_u32_digits(limbs: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(limbs.len() * 2);
    for &l in limbs {
        out.push(l as u32);
        out.push((l >> 32) as u32);
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn from_u32_digits(digits: &[u32]) -> BigUint {
    let mut limbs = Vec::with_capacity(digits.len().div_ceil(2));
    for chunk in digits.chunks(2) {
        let lo = chunk[0] as u64;
        let hi = chunk.get(1).copied().unwrap_or(0) as u64;
        limbs.push(lo | (hi << 32));
    }
    let mut out = BigUint { limbs };
    out.trim();
    out
}

fn knuth_div_u32(u_in: &[u32], v_in: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let n = v_in.len();
    let m = u_in.len() - n;
    let shift = v_in[n - 1].leading_zeros();

    let mut v = vec![0u32; n];
    if shift == 0 {
        v.copy_from_slice(v_in);
    } else {
        let mut carry = 0u32;
        for i in 0..n {
            v[i] = (v_in[i] << shift) | carry;
            carry = v_in[i] >> (32 - shift);
        }
    }

    let mut u = vec![0u32; u_in.len() + 1];
    if shift == 0 {
        u[..u_in.len()].copy_from_slice(u_in);
    } else {
        let mut carry = 0u32;
        for i in 0..u_in.len() {
            u[i] = (u_in[i] << shift) | carry;
            carry = u_in[i] >> (32 - shift);
        }
        u[u_in.len()] = carry;
    }

    let mut q = vec![0u32; m + 1];
    let vn1 = v[n - 1] as u64;
    let vn2 = v[n - 2] as u64;
    const BASE: u64 = 1u64 << 32;

    for j in (0..=m).rev() {
        let ujn = ((u[j + n] as u64) << 32) | (u[j + n - 1] as u64);
        let mut qhat = ujn / vn1;
        let mut rhat = ujn % vn1;
        while qhat >= BASE || qhat * vn2 > (rhat << 32) + (u[j + n - 2] as u64) {
            qhat -= 1;
            rhat += vn1;
            if rhat >= BASE {
                break;
            }
        }

        let mut borrow: i128 = 0;
        for i in 0..n {
            let p = qhat * (v[i] as u64);
            let t = (u[j + i] as i128) - (p as u32 as i128) - borrow;
            u[j + i] = t.rem_euclid(BASE as i128) as u32;
            borrow = ((p >> 32) as i128) - (t >> 32);
        }
        let t = (u[j + n] as i128) - borrow;
        u[j + n] = t.rem_euclid(BASE as i128) as u32;

        q[j] = qhat as u32;
        if t < 0 {
            q[j] -= 1;
            let mut carry = 0u64;
            for i in 0..n {
                let sum = (u[j + i] as u64) + (v[i] as u64) + carry;
                u[j + i] = sum as u32;
                carry = sum >> 32;
            }
            u[j + n] = u[j + n].wrapping_add(carry as u32);
        }
    }

    let mut r = vec![0u32; n];
    if shift == 0 {
        r.copy_from_slice(&u[..n]);
    } else {
        for i in 0..n - 1 {
            r[i] = (u[i] >> shift) | (u[i + 1] << (32 - shift));
        }
        r[n - 1] = u[n - 1] >> shift;
    }

    while q.last() == Some(&0) {
        q.pop();
    }
    while r.last() == Some(&0) {
        r.pop();
    }
    (q, r)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bijective_bytes_roundtrip() {
        assert_eq!(BigUint::zero().to_bijective_bytes(), Vec::<u8>::new());
        assert_eq!(BigUint::from_bijective_bytes(&[]), BigUint::zero());
        assert_eq!(BigUint::from_u64(1).to_bijective_bytes(), vec![0]);
        assert_eq!(BigUint::from_u64(256).to_bijective_bytes(), vec![255]);
        assert_eq!(BigUint::from_u64(257).to_bijective_bytes(), vec![0, 0]);
        for n in 0..=2000u64 {
            let b = BigUint::from_u64(n);
            assert_eq!(BigUint::from_bijective_bytes(&b.to_bijective_bytes()), b);
        }
    }

    #[test]
    fn mul_and_div_rem() {
        let mut a = BigUint::from_u64(1);
        for k in 2..=60u64 {
            a = a.mul_u64(k);
        }
        let mut b = BigUint::from_u64(1);
        for k in 2..=30u64 {
            b = b.mul_u64(k);
        }
        let prod = a.mul(&b);
        let (q, r) = prod.div_rem(&b);
        assert_eq!(q, a);
        assert!(r.is_zero());

        let mut prod_plus = prod.clone();
        prod_plus.add_u64(123456789);
        let (q2, r2) = prod_plus.div_rem(&b);
        assert_eq!(q2, a);
        assert_eq!(r2, BigUint::from_u64(123456789));
    }
}
