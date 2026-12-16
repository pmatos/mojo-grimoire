def main() raises:
    var xs = [range(4, 11), range(4, 11)]
    print(len(xs[0]), xs[1].__len__())
    print(next(xs[0]))
    print(len(xs[0]), xs[1].__len__())
    print(xs[0][0], xs[1][0])
