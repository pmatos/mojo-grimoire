def halves(us: SIMD[DType.float64, 4]):
    print(us.cast[DType.bfloat16]().cast[DType.float64]())


def main():
    var us: List[Float64] = [0.28417967319651427, 0.4443359256909941, 0.8261718526590778, 0.7441406408299085]
    var v = SIMD[DType.float64, 4](0)
    for i in range(4):
        v[i] = us[i]
    halves(v)
