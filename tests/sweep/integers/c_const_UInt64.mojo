def main():
    print(UInt64(18446744073709551615) + UInt64(1), UInt64(0) - UInt64(1), UInt64(18446744073709551615) * UInt64(2))
    print(UInt64(7) // UInt64(2), UInt64(7) % UInt64(2), UInt64(18446744073709551615) // UInt64(3))
    print(UInt64(2) ** UInt64(7), UInt64(2) ** UInt64(64), UInt64(3) ** UInt64(0))
    print(UInt64(1) << UInt64(63), UInt64(18446744073709551615) >> UInt64(1), ~UInt64(0))
    print(UInt64(0) < UInt64(18446744073709551615), UInt64(5) == UInt64(5))
