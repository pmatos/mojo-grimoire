def main():
    var r = range(1, 6, 2)
    ref c = r.copy()
    c.start = 2
    print(c.start, r.start)
    ref alias = r
    for i in alias:
        r.step = 3
        print(i, r.step)
    print(List[Int](r), List[Int](c))
