#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Nat(Vec<u32>);
const BASE: u64 = 1_000_000_000;
impl Nat {
    pub fn from(mut n: u128) -> Self {
        let mut digits = vec![];
        while n != 0 {
            digits.push((n % BASE as u128) as u32);
            n /= BASE as u128;
        }
        Self(digits)
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    pub fn parse(text: &str) -> Option<Self> {
        let mut n = Self::from(0);
        for c in text.chars().filter(|c| *c != '_') {
            n = n
                .mul(&Self::from(10))
                .add(&Self::from(c.to_digit(10)? as u128));
        }
        Some(n)
    }
    pub fn cmp(&self, rhs: &Self) -> std::cmp::Ordering {
        self.0
            .len()
            .cmp(&rhs.0.len())
            .then_with(|| self.0.iter().rev().cmp(rhs.0.iter().rev()))
    }
    pub fn sub(&self, rhs: &Self) -> Self {
        assert!(self.cmp(rhs) != std::cmp::Ordering::Less);
        let mut out = self.0.clone();
        let mut borrow = 0i64;
        for (i, digit) in out.iter_mut().enumerate() {
            let n = *digit as i64 - rhs.0.get(i).copied().unwrap_or(0) as i64 - borrow;
            borrow = i64::from(n < 0);
            *digit = (n + borrow * BASE as i64) as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self(out)
    }
    pub fn div_rem(&self, rhs: &Self) -> Option<(Self, Self)> {
        if rhs.is_zero() {
            return None;
        }
        let mut rem = Self::from(0);
        let mut out = vec![];
        for digit in self.0.iter().rev() {
            rem = rem
                .mul(&Self::from(BASE as u128))
                .add(&Self::from(*digit as u128));
            let (mut low, mut high) = (0u64, BASE);
            while low + 1 < high {
                let mid = (low + high) / 2;
                if rhs.mul(&Self::from(mid as u128)).cmp(&rem) != std::cmp::Ordering::Greater {
                    low = mid;
                } else {
                    high = mid;
                }
            }
            out.push(low as u32);
            rem = rem.sub(&rhs.mul(&Self::from(low as u128)));
        }
        out.reverse();
        while out.last() == Some(&0) {
            out.pop();
        }
        Some((Self(out), rem))
    }
    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = vec![];
        let mut carry = 0u64;
        for i in 0..self.0.len().max(rhs.0.len()) {
            let n = self.0.get(i).copied().unwrap_or(0) as u64
                + rhs.0.get(i).copied().unwrap_or(0) as u64
                + carry;
            out.push((n % BASE) as u32);
            carry = n / BASE;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        Self(out)
    }
    pub fn mul(&self, rhs: &Self) -> Self {
        let mut out = vec![0u32; self.0.len() + rhs.0.len()];
        for (i, a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, b) in rhs.0.iter().enumerate() {
                let n = out[i + j] as u64 + *a as u64 * *b as u64 + carry;
                out[i + j] = (n % BASE) as u32;
                carry = n / BASE;
            }
            out[i + rhs.0.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self(out)
    }
    pub fn pow(&self, exponent: &Self) -> Self {
        let mut n = exponent.clone();
        let mut base = self.clone();
        let mut out = Self::from(1);
        while !n.0.is_empty() {
            if n.0[0] % 2 == 1 {
                out = out.mul(&base);
            }
            let mut carry = 0u64;
            for digit in n.0.iter_mut().rev() {
                let value = carry * BASE + *digit as u64;
                *digit = (value / 2) as u32;
                carry = value % 2;
            }
            while n.0.last() == Some(&0) {
                n.0.pop();
            }
            if !n.0.is_empty() {
                base = base.mul(&base);
            }
        }
        out
    }
    pub fn lists(&self, capacity: u64) -> Self {
        fn sum(base: &Nat, n: u128) -> (Nat, Nat) {
            if n == 0 {
                return (Nat::from(1), Nat::from(0));
            }
            let (power, total) = sum(base, n / 2);
            let squared = power.mul(&power);
            let total = total.mul(&Nat::from(1).add(&power));
            if n.is_multiple_of(2) {
                (squared, total)
            } else {
                (squared.mul(base), total.add(&squared))
            }
        }
        sum(self, capacity as u128 + 1).1
    }
}
impl std::fmt::Display for Nat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Some(last) = self.0.last() else {
            return write!(f, "0");
        };
        write!(f, "{last}")?;
        for digit in self.0[..self.0.len() - 1].iter().rev() {
            write!(f, "{digit:09}")?;
        }
        Ok(())
    }
}
