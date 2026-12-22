def f() -> Int:
    var i = 1
    try:
        return i
    finally:
        i += 5
        print("read", i)


def main():
    print("got", f())
    print("end")
