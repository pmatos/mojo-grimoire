def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[0:3:2])
    var a = xs[0:3:2]
    a[1] = 4
    print(xs[2], a[1])
    xs.append(5)
    print(a, xs)
