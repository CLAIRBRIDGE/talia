use std::sync::OnceLock;

pub(in crate::explore) const MAX_IDS: usize = if (u32::MAX as usize) < super::visited::UNRESERVED {
    u32::MAX as usize
} else {
    super::visited::UNRESERVED
};
#[cfg(target_pointer_width = "64")]
const _: () = assert!(MAX_IDS == u32::MAX as usize);
const MAX_PRODUCT_VERTICES: usize = (u32::MAX / 2) as usize;

fn limits() -> (usize, usize) {
    static LIMITS: OnceLock<(usize, usize)> = OnceLock::new();
    *LIMITS.get_or_init(|| {
        let value = crate::test_hook!("ID_LIMIT").unwrap_or_default();
        let mut parts = value.split(',').map(|part| part.parse::<usize>().ok());
        let ids = parts.next().flatten().filter(|&limit| limit < MAX_IDS);
        let product = parts.next().flatten().filter(|&limit| limit < MAX_IDS);
        (ids.unwrap_or(MAX_IDS), product.unwrap_or(MAX_IDS))
    })
}

pub(in crate::explore) fn max_ids() -> usize {
    limits().0
}

pub(in crate::explore) fn successors_of_one_state(count: usize) -> Result<(), String> {
    counted(count, "successors of one state").map(drop)
}

pub(in crate::explore) fn payload_bytes(count: usize) -> Result<u32, String> {
    counted(count, "bytes in the liveness data of one edge")
}

pub(in crate::explore) fn product_vertex_id(id: usize) -> Result<u32, String> {
    checked(id, limits().1.min(MAX_PRODUCT_VERTICES), "product states")
}

pub(in crate::explore) fn implicit_product_limit() -> usize {
    limits().1.min((u32::MAX - 8) as usize)
}

pub(in crate::explore) fn product_edge_id(id: usize) -> Result<u32, String> {
    checked(id, limits().1, "product edges")
}

pub(in crate::explore) fn state_id(id: usize) -> Result<u32, String> {
    numbered(id, "states")
}

pub(in crate::explore) fn provisional_state_id(id: usize) -> Result<u32, String> {
    checked(id, MAX_IDS, "states")
}

pub(in crate::explore) fn edge_id(id: usize) -> Result<u32, String> {
    numbered(id, "edges")
}

fn numbered(id: usize, what: &str) -> Result<u32, String> {
    checked(id, max_ids(), what)
}

fn checked(id: usize, limit: usize, what: &str) -> Result<u32, String> {
    if id < limit {
        Ok(id as u32)
    } else {
        Err(too_many(limit, what))
    }
}

fn counted(count: usize, what: &str) -> Result<u32, String> {
    u32::try_from(count).map_err(|_| too_many(MAX_IDS, what))
}

const FOUND: &str = "the native search found more than ";

pub(in crate::explore) fn is_limit_error(message: &str) -> bool {
    message.contains(FOUND)
}

pub(in crate::explore) fn too_many_states() -> String {
    too_many(max_ids(), "states")
}

fn too_many(limit: usize, what: &str) -> String {
    let limit = grouped(limit);
    format!("{FOUND}{limit} {what}; a native search with more than {limit} {what} is not supported")
}

fn grouped(value: usize) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_limit_keeps_the_sentinel_out_of_every_id() {
        assert_eq!(MAX_IDS, u32::MAX as usize);
        assert_eq!(checked(MAX_IDS - 1, MAX_IDS, "states"), Ok(u32::MAX - 1));
        assert_eq!(
            checked(MAX_IDS, MAX_IDS, "states").unwrap_err(),
            "the native search found more than 4,294,967,295 states; a native search with more than 4,294,967,295 states is not supported"
        );
        assert_eq!(grouped(0), "0");
        assert_eq!(grouped(999), "999");
        assert_eq!(grouped(1000), "1,000");
        assert_eq!(counted(MAX_IDS, "x"), Ok(u32::MAX));
        assert!(
            counted(MAX_IDS + 1, "x")
                .unwrap_err()
                .contains("more than 4,294,967,295 x")
        );
        let key = |vertex: usize, pending: usize| vertex * 2 + pending;
        assert!(key(MAX_PRODUCT_VERTICES - 1, 1) < u32::MAX as usize);
        assert_eq!(
            checked(MAX_PRODUCT_VERTICES, MAX_PRODUCT_VERTICES, "product states").unwrap_err(),
            "the native search found more than 2,147,483,647 product states; a native search with more than 2,147,483,647 product states is not supported"
        );
    }
}
