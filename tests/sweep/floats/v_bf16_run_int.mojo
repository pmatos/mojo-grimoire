def main() raises:
    var ns: List[Int64] = [2**40 + 2**32 + 1, 2**40 + 2**32, 2**60 + 2**52 + 1]
    for n in ns:
        print(Int64(BFloat16(n)), Int64(n.cast[DType.bfloat16]()))
