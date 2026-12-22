def f() -> List[Int]:
    var l: List[Int] = [1]
    try:
        return l^
    finally:
        l = [2, 3]
        print("read", len(l))


def main():
    print("got", len(f()))
    print("end")
