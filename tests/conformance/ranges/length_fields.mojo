def main():
    var r = range(7, -2, -2)
    print(len(r))
    r.idx = -1
    print(len(r), r.__len__())
    r.start = -2
    r.end = 10
    r.step = 2
    print(len(r), r.__len__())
    r.idx = 0
    print(len(r), r.__len__(), len(List[Int](r)))
