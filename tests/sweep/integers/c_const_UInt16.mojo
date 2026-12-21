def main():
    print(UInt16(65535) + UInt16(1), UInt16(0) - UInt16(1), UInt16(65535) * UInt16(2))
    print(UInt16(7) // UInt16(2), UInt16(7) % UInt16(2), UInt16(65535) // UInt16(3))
    print(UInt16(2) ** UInt16(7), UInt16(2) ** UInt16(16), UInt16(3) ** UInt16(0))
    print(UInt16(1) << UInt16(15), UInt16(65535) >> UInt16(1), ~UInt16(0))
    print(UInt16(0) < UInt16(65535), UInt16(5) == UInt16(5))
