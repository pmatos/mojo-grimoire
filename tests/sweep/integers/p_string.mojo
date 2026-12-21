def main():
    var a = Int8(-5)
    var b = UInt64(18446744073709551615)
    var s = String(a) + "," + String(b)
    print(s)
    print(a, b, sep="|")
    print(String(Int128(-1)), String(UInt8(0)))
