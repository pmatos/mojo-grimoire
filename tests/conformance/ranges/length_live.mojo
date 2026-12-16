def main() raises:
    var r = range(19, -1, -3)
    var copy = iter(r)
    ref alias = r
    print(len(r), r.__len__(), len(copy))
    print(next(alias), len(r), r.__len__())
    print(len(copy), copy.__next__(), len(copy), len(alias))
    for i in r:
        print(i, len(r), copy.__len__())
    print(r.start, len(r), len(List[Int](copy)))
