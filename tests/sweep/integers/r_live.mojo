def main() raises:
    var r = range(UInt8(250), UInt8(255), UInt8(4))
    print(next(r), r.start, r.idx, len(r))
    print(next(r), r.start, r.idx, len(r))
    try:
        print(next(r))
    except e:
        print(e)
