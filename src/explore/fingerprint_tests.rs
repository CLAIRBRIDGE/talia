use super::{fingerprint::FINGERPRINT_KEY, *};
use polyval::universal_hash::UniversalHash;

const MODULUS_LOW: u128 = 1 | 1 << 121 | 1 << 126 | 1 << 127;

fn dot(a: u128, b: u128) -> u128 {
    let (mut low, mut high) = (0u128, 0u128);
    for i in 0..128 {
        if b >> i & 1 == 1 {
            low ^= a << i;
            if i > 0 {
                high ^= a >> (128 - i);
            }
        }
    }
    for _ in 0..128 {
        if low & 1 == 1 {
            low ^= MODULUS_LOW;
            high ^= 1;
        }
        low = low >> 1 | high << 127;
        high >>= 1;
    }
    assert_eq!(high, 0);
    low
}

fn reference_polyval(key: u128, blocks: &[u128]) -> u128 {
    blocks.iter().fold(0, |sum, &block| dot(sum ^ block, key))
}

fn reference_fingerprint(bytes: &[u8]) -> Fingerprint {
    let mut blocks: Vec<u128> = bytes
        .chunks(16)
        .map(|chunk| {
            let mut block = [0; 16];
            block[..chunk.len()].copy_from_slice(chunk);
            u128::from_le_bytes(block)
        })
        .collect();
    blocks.push(bytes.len() as u128);
    let sum = reference_polyval(u128::from_le_bytes(FINGERPRINT_KEY), &blocks);
    Fingerprint(sum as u64, (sum >> 64) as u64)
}

fn block(hex: &str) -> [u8; 16] {
    std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn the_reference_and_the_crate_give_the_vector_of_rfc_8452_appendix_a() {
    let key = block("25629347589242761d31f826ba4b757b");
    let x1 = block("4f4f95668c83dfb6401762bb2d01a262");
    let x2 = block("d1a24ddd2721d006bbe45f20d3c9f362");
    let expected = block("f7a3b47b846119fae5b7866cf5e5b77e");
    let blocks = [x1, x2].map(u128::from_le_bytes);
    let reference = reference_polyval(u128::from_le_bytes(key), &blocks);
    assert_eq!(reference.to_le_bytes(), expected);
    let mut crate_hash = polyval::Polyval::new(&key.into());
    crate_hash.update(&[x1.into(), x2.into()]);
    let tag: [u8; 16] = crate_hash.finalize().into();
    assert_eq!(tag, expected);
}

#[test]
fn the_fingerprint_is_the_reference_polyval_for_every_length_to_200() {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    eprintln!(
        "cpu avx {} pclmulqdq {}",
        std::arch::is_x86_feature_detected!("avx"),
        std::arch::is_x86_feature_detected!("pclmulqdq")
    );
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let bytes: Vec<u8> = (0..200)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    for length in 0..=200 {
        let input = &bytes[..length];
        assert_eq!(
            fingerprint(input),
            reference_fingerprint(input),
            "length {length}"
        );
    }
}

#[test]
fn the_fingerprint_has_the_pinned_value_on_every_target() {
    let counting: Vec<u8> = (0..17).collect();
    let cases: [(&[u8], Fingerprint); 4] = [
        (&[], Fingerprint(0, 0)),
        (&[0x2a], Fingerprint(0xef3e5cad801efd8a, 0x5a7c73db49bd4673)),
        (
            &counting[..16],
            Fingerprint(0x074eda87b5ae9f69, 0x5ff12338d3284ef9),
        ),
        (
            &counting,
            Fingerprint(0xbc96266d3c1042ee, 0xced399ca38363419),
        ),
    ];
    for (input, expected) in cases {
        assert_eq!(fingerprint(input), expected, "{input:?}");
        assert_eq!(reference_fingerprint(input), expected, "{input:?}");
    }
}

#[test]
fn a_zero_byte_at_the_end_changes_the_fingerprint() {
    let short = fingerprint(&[0x2a]);
    let long = fingerprint(&[0x2a, 0]);
    assert_ne!(short, long);
    assert_eq!(long, Fingerprint(0x9d519a4948ed0ef3, 0xbb9a35e535ad30c3));
    assert_ne!(fingerprint(&[]), fingerprint(&[0]));
}

#[test]
fn the_longest_key_keeps_the_largest_length() {
    let longest = LongestKey::default();
    for length in [3, 40, 7] {
        longest.note(&EncodedState::from_bytes(vec![1; length]));
    }
    assert_eq!(longest.get(), 40);
}
