def inc(x: Int) -> Int:
    return x + 1

def main():
    var g = inc
    var h = g^
    print(h(1), g(2))
