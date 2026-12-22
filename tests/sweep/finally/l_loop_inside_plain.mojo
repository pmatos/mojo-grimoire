def f(n: Int) -> Int:
    var x = 7
    try:
        for i in range(n):
            if i == 2:
                return x
    finally:
        print("read", x)
    return -1


def main():
    print("got", f(5))
    print("got", f(1))
    print("end")
