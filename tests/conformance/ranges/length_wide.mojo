def main() raises:
    var r = range(-9223372036854775808, 9223372036854775807, 9223372036854775807)
    print(len(r), r.__len__())
    for i in range(3):
        print(next(r))
        print(len(r), r.__len__())
