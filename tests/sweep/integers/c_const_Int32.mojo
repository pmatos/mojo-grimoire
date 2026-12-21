def main():
    print(Int32(2147483647) + Int32(1), Int32(-2147483648) - Int32(1), Int32(2147483647) * Int32(2))
    print(Int32(7) // Int32(2), Int32(7) % Int32(2), Int32(2147483647) // Int32(3))
    print(Int32(2) ** Int32(7), Int32(2) ** Int32(32), Int32(3) ** Int32(0))
    print(Int32(1) << Int32(31), Int32(2147483647) >> Int32(1), ~Int32(0))
    print(Int32(-2147483648) < Int32(2147483647), Int32(5) == Int32(5))
    print(-Int32(-2147483648), Int32(-7) // Int32(2), Int32(-7) % Int32(2), Int32(7) // Int32(-2))
