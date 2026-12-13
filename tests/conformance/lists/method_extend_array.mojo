def main():
    var xs: List[Int] = [1]
    var a = [2, 3]
    xs.extend(a)
    a[0] = 4
    print(len(xs), xs[1], xs[2], a[0])
