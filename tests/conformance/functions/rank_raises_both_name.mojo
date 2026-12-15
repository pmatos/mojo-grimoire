def inc(x: Int) -> Int:
    return x + 1

def run(g: def(x: Int) thin raises -> Int) -> Int:
    return 1

def run(g: def(mut x: Int) thin raises -> Int) -> Int:
    return 2

def main():
    print(run(inc))
