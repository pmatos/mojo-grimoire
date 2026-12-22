def f(k: Int) -> Int:
    var l: List[Int] = [1, 2]
    ref r = l[0]
    try:
        if k == 1:
            l.append(3)
            return 1
    finally:
        print("fin")
    print("read", r)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
