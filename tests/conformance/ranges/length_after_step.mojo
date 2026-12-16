def main() raises:
    var r = range(9223372036854775807, -9223372036854775808, -2)
    print(next(r))
    print(len(r), r.__len__())
    print(next(r))
    print(len(r), r.__len__())
