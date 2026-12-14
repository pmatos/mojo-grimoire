def main():
    var low = -9223372036854775808
    var high = 9223372036854775807
    for i in range(low, high):
        print(i)
        if i == low + 2:
            break
    for i in range(low, high, high): print(i)
    for i in range(high - 1, high, 3): print(i)
    for i in range(1, low, low): print(i)
