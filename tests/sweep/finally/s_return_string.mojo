def f() -> String:
    try:
        return "a"
    finally:
        return "b"


def main():
    print("got", f())
    print("end")
