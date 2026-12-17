def main() raises:
    var span = range(7, 0, -2)
    var cursor = iter(span)
    var s = String()
    try:
        print(Int(s), next(cursor))
    except e:
        print(e)
    print(next(cursor))
    try:
        print(next(cursor), Int(s))
    except e:
        print(e)
    print(next(cursor))
    try:
        s += String(next(cursor))
        s += String(next(cursor))
    except e:
        print(e, s)
