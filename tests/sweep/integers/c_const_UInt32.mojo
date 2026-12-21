def main():
    print(UInt32(4294967295) + UInt32(1), UInt32(0) - UInt32(1), UInt32(4294967295) * UInt32(2))
    print(UInt32(7) // UInt32(2), UInt32(7) % UInt32(2), UInt32(4294967295) // UInt32(3))
    print(UInt32(2) ** UInt32(7), UInt32(2) ** UInt32(32), UInt32(3) ** UInt32(0))
    print(UInt32(1) << UInt32(31), UInt32(4294967295) >> UInt32(1), ~UInt32(0))
    print(UInt32(0) < UInt32(4294967295), UInt32(5) == UInt32(5))
