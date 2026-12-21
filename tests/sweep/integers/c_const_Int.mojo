def main():
    print(Int(9223372036854775807) + Int(1), Int(-9223372036854775808) - Int(1), Int(9223372036854775807) * Int(2))
    print(Int(7) // Int(2), Int(7) % Int(2), Int(9223372036854775807) // Int(3))
    print(Int(2) ** Int(7), Int(2) ** Int(64), Int(3) ** Int(0))
    print(Int(1) << Int(63), Int(9223372036854775807) >> Int(1), ~Int(0))
    print(Int(-9223372036854775808) < Int(9223372036854775807), Int(5) == Int(5))
    print(-Int(-9223372036854775808), Int(-7) // Int(2), Int(-7) % Int(2), Int(7) // Int(-2))
