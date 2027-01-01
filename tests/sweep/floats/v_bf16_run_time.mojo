def main() raises:
    var us: List[Float64] = [0.28417967319651427, 0.4443359256909941, 0.8261718526590778, 0.7441406408299085, 0.2841796]
    for u in us:
        print(Float64(BFloat16(u)), Float64(u.cast[DType.bfloat16]()))
