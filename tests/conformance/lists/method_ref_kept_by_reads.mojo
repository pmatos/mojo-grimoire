def main():
    var xs: List[Int] = [1, 2]
    ref r = xs[0]
    print(xs.__len__(), xs.count(1), xs.__contains__(2), xs.__bool__())
    print(r)
