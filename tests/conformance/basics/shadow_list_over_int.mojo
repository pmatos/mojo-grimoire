def main():
    var x = 1
    if True:
        var x: List[Int] = [1]
        x.append(2)
        print("in", len(x))
    print("out", x + 1)
