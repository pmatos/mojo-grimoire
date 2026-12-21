def main() raises:
    var r = range(UInt8(251), UInt8(255), UInt8(3))
    print(len(r), r[0], r[1])
    print(next(r))
    print(next(r))
