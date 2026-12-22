def main():
    var xs = [1, 2]
    for x in xs:
        print(x)
    for var x in xs:
        x += 1
        print(x)
    for ref x in xs:
        x += 1
    print(xs)
    for x in xs^:
        print(x)
    for x in [7, 8]:
        print(x)
