"""Reserve one unit of an item for an order. Two requests may run at the same time."""

SOLD_OUT = "sold out"
RESERVED = "reserved"


async def reserve(db, order_id, sku):
    """The version under audit: it reads the stock, checks it, and writes it back."""
    row = await db.fetch_one(
        "SELECT stock FROM items WHERE sku = $1",
        sku,
    )
    if row["stock"] < 1:
        return SOLD_OUT
    await db.execute(
        "UPDATE items SET stock = $1 WHERE sku = $2",
        row["stock"] - 1,
        sku,
    )
    await db.execute(
        "INSERT INTO reservations (order_id, sku) VALUES ($1, $2)",
        order_id,
        sku,
    )
    return RESERVED


async def reserve_fixed(db, order_id, sku):
    """The repair: one statement checks and takes the unit, so no other request runs between them."""
    row = await db.fetch_one(
        "UPDATE items SET stock = stock - 1 WHERE sku = $1 AND stock >= 1 RETURNING stock",
        sku,
    )
    if row is None:
        return SOLD_OUT
    await db.execute(
        "INSERT INTO reservations (order_id, sku) VALUES ($1, $2)",
        order_id,
        sku,
    )
    return RESERVED
