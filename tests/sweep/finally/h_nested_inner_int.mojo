def f(n: Int) -> Int:
    var i = n
    try:
        try:
            return i
        finally:
            print("read", i)
    finally:
        print("outer")


def main():
    print("got", f(2))
    print("end")
