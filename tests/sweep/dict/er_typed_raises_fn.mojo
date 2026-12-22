from std.collections.dict import DictKeyError


def f(s: Dict[Int, Int]) raises DictKeyError[Int] -> Int:
    return s[1]


def main():
    try: print(f({2: 1}))
    except er: print("E", er)
