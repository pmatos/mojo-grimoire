def h(mut a: Int) -> Int:
    return a

def g(b: Bool):
    print(h(b) + nope)

def main():
    g(True)
