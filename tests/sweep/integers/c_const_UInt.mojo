def main():
    print(UInt(18446744073709551615) + UInt(1), UInt(0) - UInt(1), UInt(18446744073709551615) * UInt(2))
    print(UInt(7) // UInt(2), UInt(7) % UInt(2), UInt(18446744073709551615) // UInt(3))
    print(UInt(2) ** UInt(7), UInt(2) ** UInt(64), UInt(3) ** UInt(0))
    print(UInt(1) << UInt(63), UInt(18446744073709551615) >> UInt(1), ~UInt(0))
    print(UInt(0) < UInt(18446744073709551615), UInt(5) == UInt(5))
