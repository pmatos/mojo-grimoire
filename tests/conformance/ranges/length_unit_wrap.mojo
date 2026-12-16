def main() raises:
    var r = range(7)
    ref head = r.curr
    ref bound = r.end
    head = 9223372036854775807
    bound = -9223372036854775807
    print(head, bound, len(r), r.__len__(), r[0], r[1])
    print(next(r))
    print(head, bound, len(r), r.__len__(), r[0])
    print(r.__next__())
    print(head, bound, len(r), r.__len__())
