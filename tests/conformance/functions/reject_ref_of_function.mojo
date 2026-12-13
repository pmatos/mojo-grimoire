def inc(x: Int) -> Int:
    return x + 1

def main():
    ref r = inc
    print(r(1))
