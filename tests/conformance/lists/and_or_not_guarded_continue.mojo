def never_taken() -> Bool:
    return False


def mk(k: Int) -> List[Int]:
    print("mk", k)
    var r: List[Int] = []
    var i = 0
    while i < k:
        if never_taken(): continue
        r.append(i)
        i += 1
    return r^


def main():
    var xs: List[Int] = [1]
    var e: List[Int] = []
    print(not xs, not e)
    var x = 0
    print(xs or x, x or xs, xs and x)
    var bs: List[Bool] = [True]
    print(xs and bs)
    var q: Bool = not xs
    print(q)
    print(len(mk(1) and mk(2)))
    print(len(mk(0) or mk(3)))
    print(not mk(1), not mk(0))
    print(len(xs.copy() and e.copy()))
    var ys: List[Int] = [2, 3]
    print(len(xs^ or ys^))
    var zs: List[Int] = [4, 5]
    if zs:
        print("zs")
    while zs:
        _ = zs.pop()
        print(len(zs))
