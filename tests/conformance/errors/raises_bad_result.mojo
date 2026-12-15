def boom(x: Int) raises -> Int:
    if x == 0:
        raise Error("boom")
    return x

def main():
    var v: Bool = boom(1)
