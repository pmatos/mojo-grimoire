def f(l: List[Int]) -> Int:
    for i in l:
        try:
            if i == 2:
                return i
        finally:
            print("read", i)
    return -1


def main():
    var l: List[Int] = [1, 2, 3]
    print("got", f(l))
    print("end")
