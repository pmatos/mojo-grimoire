def main():
    var r = range(2, 14, 3)
    var xs = List[Int](r)
    try:
        var s = range(xs.index(5), xs.index(11))
        print(List[Int](s))
        for i in range(xs.index(8), xs.index(12)):
            print(i)
    except err:
        print(err)
    print(r.start, xs)
