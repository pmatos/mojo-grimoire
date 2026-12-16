def main():
    var r = range(6, 1, -2)
    print(len(r), r.__len__())
    r.step = 0
    print(len(r), r.__len__())
    try:
        print(next(r), r.start, r.idx, len(r))
    except err:
        print(err, r.start, r.idx, len(r))
    r.step = -1
    print(len(r), r.__len__())
