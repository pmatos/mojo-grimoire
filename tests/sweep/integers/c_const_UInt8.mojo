def main():
    print(UInt8(255) + UInt8(1), UInt8(0) - UInt8(1), UInt8(255) * UInt8(2))
    print(UInt8(7) // UInt8(2), UInt8(7) % UInt8(2), UInt8(255) // UInt8(3))
    print(UInt8(2) ** UInt8(7), UInt8(2) ** UInt8(8), UInt8(3) ** UInt8(0))
    print(UInt8(1) << UInt8(7), UInt8(255) >> UInt8(1), ~UInt8(0))
    print(UInt8(0) < UInt8(255), UInt8(5) == UInt8(5))
