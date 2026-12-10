def main():
    var xs: List[Int] = [1, 1, 2]
    if xs.count(1) == 2 and xs.__contains__(2):
        print("yes")
    while xs.__contains__(1):
        _ = xs.pop(0)
    print(len(xs))
