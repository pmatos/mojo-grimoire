def main():
    var xs: List[Int] = [1, 2, 3]
    xs.insert(0, 5)
    xs.insert(2, 6)
    xs.insert(len(xs), 7)
    print(len(xs), xs[0], xs[1], xs[2], xs[3], xs[4], xs[5])
    var ys: List[Int] = []
    var i = 0
    while i < 3:
        ys.insert(0, i)
        i += 1
    print(ys[0], ys[1], ys[2])
