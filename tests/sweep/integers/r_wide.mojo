def main():
    var c = UInt256(2) ** 200
    print(len(range(c, c + 5)))
    for i in range(c, c + 2):
        print(i)
