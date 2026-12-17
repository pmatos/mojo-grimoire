def main():
    var a = [String(7), String(35)]
    a[1] += String(6)
    var xs: List[String] = [a[1], a[0]]
    var ys = xs.copy()
    print(xs == ys, xs)
    ys[0] += String(9)
    print(xs != ys, xs, ys)
    try:
        print(ys.index(String(7)))
        print(ys.index(String(1)))
    except e:
        print(e)
