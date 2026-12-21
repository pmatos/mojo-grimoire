def main():
    print(Int8(127) + Int8(1), Int8(-128) - Int8(1), Int8(127) * Int8(2))
    print(Int8(7) // Int8(2), Int8(7) % Int8(2), Int8(127) // Int8(3))
    print(Int8(2) ** Int8(7), Int8(2) ** Int8(8), Int8(3) ** Int8(0))
    print(Int8(1) << Int8(7), Int8(127) >> Int8(1), ~Int8(0))
    print(Int8(-128) < Int8(127), Int8(5) == Int8(5))
    print(-Int8(-128), Int8(-7) // Int8(2), Int8(-7) % Int8(2), Int8(7) // Int8(-2))
