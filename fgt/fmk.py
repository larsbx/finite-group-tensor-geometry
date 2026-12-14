"""Optional pinned finite-math-kernels codec adapter.

No fallback parser. This is a transport check; the actual groups are replayed
independently and the record cannot confer character-table proof authority.
"""
from fgt.groups import replay

FMK_REVISION = "1848ecc80c7095451b8e7d2a789818df3807be3a"

def schema():
    from certified_records.codec import Schema
    return Schema("fgt-intersection-v1", (("a_order",64),("b_order",64),
        ("intersection_order",64),("product_order",64)))

def actual(a, b):
    h, ab = replay(a,b)
    return len(a),len(b),h,ab

def produce(a,b):
    from certified_records.codec import encode
    return encode(schema(),actual(a,b))

def verify(line,a,b):
    from certified_records.codec import decode,first_mismatch
    spec=schema()
    return first_mismatch(spec,decode(spec,line),actual(a,b))
