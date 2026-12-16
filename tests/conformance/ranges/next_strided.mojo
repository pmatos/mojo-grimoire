def main():
    var r = range(7, 0, -4)
    ref other = r
    for i in range(4):
        try:
            print(other.__next__())
        except err:
            print("done", err)
        print(r.start, r.idx, List[Int](r))
