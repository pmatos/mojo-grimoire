def main():
    var a = Int8(-1)
    print(UInt8(a), UInt16(a), Int16(a), UInt64(a), Int(a), UInt(a))
    var b = UInt8(200)
    print(Int8(b), Int16(b), Int(b))
    var c = Int(-1)
    print(UInt(c), UInt8(c), Int128(c), UInt128(c))
    var d = UInt(18446744073709551615)
    print(Int(d), Int64(d), UInt8(d))
