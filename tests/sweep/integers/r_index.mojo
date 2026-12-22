def main():
    var r = range(Int8(100), Int8(120))
    var s = range(Int8(10), Int8(100), Int8(30))
    var n = range(10, 20)
    print(r[0], r[50], r[Int16(3)], r[-1])
    print(s[1], s[5], n[UInt8(4)], n.__getitem__(Int8(1)))
