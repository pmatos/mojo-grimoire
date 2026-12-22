def f() -> Int:
    var l: List[Int] = [1]
    try:
        print("try")
        return l[0]
    finally:
        print("fin")
        print("read", l[0])


def main():
    var g = f()
    print("got", g)
    print("end")
