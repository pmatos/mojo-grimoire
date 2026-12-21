def main():
    print(Int16(32767) + Int16(1), Int16(-32768) - Int16(1), Int16(32767) * Int16(2))
    print(Int16(7) // Int16(2), Int16(7) % Int16(2), Int16(32767) // Int16(3))
    print(Int16(2) ** Int16(7), Int16(2) ** Int16(16), Int16(3) ** Int16(0))
    print(Int16(1) << Int16(15), Int16(32767) >> Int16(1), ~Int16(0))
    print(Int16(-32768) < Int16(32767), Int16(5) == Int16(5))
    print(-Int16(-32768), Int16(-7) // Int16(2), Int16(-7) % Int16(2), Int16(7) // Int16(-2))
