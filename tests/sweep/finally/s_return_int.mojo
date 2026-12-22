def f() -> Int:
    try:
        return 1
    finally:
        return 2


def main():
    print("got", f())
    print("end")
